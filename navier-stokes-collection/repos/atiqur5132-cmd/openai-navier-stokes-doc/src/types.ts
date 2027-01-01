export interface TweetData {
  id: string;
  authorName: string;
  handle: string;
  avatarUrl?: string;
  avatarColor?: string;
  verified: boolean;
  verifiedType?: 'blue' | 'gold' | 'gray';
  timestamp: string;
  text: string;
  highlightWords?: string[];
  metrics: {
    replies: string;
    reposts: string;
    likes: string;
    views: string;
  };
  linkUrl: string;
  mediaBadge?: string;
  mediaType?: 'image' | 'code' | 'diagram';
}

export interface WordTimestamp {
  offset: number;
  duration: number;
  text: string;
}

export interface TimestampsData {
  voice: string;
  totalDuration: number;
  totalFrames: number;
  words: WordTimestamp[];
  paragraphs: string[];
}
